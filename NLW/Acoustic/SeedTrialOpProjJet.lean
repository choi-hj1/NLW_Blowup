module

public import NLW.Acoustic.SeedTrialOpProj
public import NLW.Acoustic.SeedTrialOpJet
import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives in the outer variables and derivatives along the letters

Section 6.1. Near a point `y₀` of the unit sphere use the coordinates `w` with `y = y₀ + S⁻¹ w`, in
which the sphere of radius `S` has curvature `1 / S`. The derivatives of `u(x, Θ, y / |y|)` in `(x,
Θ, w)` through order `m` are bounded by the derivatives of `u` along `∂_x`, the torus and the scaled
rotations, uniformly in `S ≥ 1`. Conversely, the derivatives of `u` along these fields are bounded
by the derivatives of `u(x, Θ, y)` itself in these coordinates.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

private theorem sum_smallJet_le {A I : Type*} [Fintype I] [CommRing A] [Algebra ℝ A]
    (p : Seminorm ℝ A) (D : I → Derivation ℝ A A) (n : ℕ) (f : A) :
    ∑ i, smallJet p D n (D i f) ≤ smallJet p D (n + 1) f :=
  le_add_of_nonneg_left (apply_nonneg p f)

/-- The derivatives of the dual covectors on the sphere are bounded. -/
private theorem exists_coframe_le (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : Option Letters) (i : ℕ), i ≤ n →
    ∀ z : Outer, ‖z.2.2‖ = 1 → ‖iteratedFDeriv ℝ i (seedTrialOpCoframe j) z‖ ≤ M := by
  let s : Set Outer := (fun y : Space => ((0, (0, 0), y) : Outer)) '' Metric.sphere 0 1
  have hs : IsCompact s := (isCompact_sphere (0 : Space) 1).image (by fun_prop)
  have hsub : s ⊆ seedTrialOpPunctured := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_seedTrialOpPunctured (by simpa using hy)
  have h (j : Option Letters) (i : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Outer, ‖z.2.2‖ = 1 →
      ‖iteratedFDeriv ℝ i (seedTrialOpCoframe j) z‖ ≤ M := by
    have hc : ContinuousOn (iteratedFDeriv ℝ i (seedTrialOpCoframe j)) s := by
      have h := ((contDiffOn_seedTrialOpCoframe j).continuousOn_iteratedFDerivWithin
        (cast_le_infty i) isOpen_seedTrialOpPunctured.uniqueDiffOn).mono hsub
      refine h.congr fun z hz => ?_
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_seedTrialOpPunctured (hsub hz)]
    obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hc
    refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
    have h₁ : (fun w => seedTrialOpCoframe j (w + (z.1, z.2.1, (0 : Space)))) =
        seedTrialOpCoframe j := by
      funext w
      rcases j with _ | j | j
      · rfl
      · rfl
      · simp only [seedTrialOpCoframe, Prod.snd_add, add_zero]
    have h₂ : z = (0, (0, 0), z.2.2) + (z.1, z.2.1, (0 : Space)) :=
      Prod.ext (zero_add _).symm (Prod.ext (zero_add z.2.1).symm (add_zero _).symm)
    rw [h₂, ← iteratedFDeriv_comp_add_right, h₁]
    exact (hM _ ⟨z.2.2, by simpa using hz, rfl⟩).trans (le_max_left _ _)
  choose M hM₀ hM using h
  refine ⟨∑ j, ∑ i ∈ range (n + 1), M j i, sum_nonneg fun j _ => sum_nonneg fun i _ => hM₀ j i,
    fun j i hi z hz => (hM j i z hz).trans ?_⟩
  exact (single_le_sum (f := fun i => M j i) (fun i _ => hM₀ j i)
    (mem_range.2 (Nat.lt_succ_iff.2 hi))).trans (single_le_sum
      (f := fun j => ∑ i ∈ range (n + 1), M j i) (fun j _ => sum_nonneg fun i _ => hM₀ j i)
        (Finset.mem_univ j))

/-- The coordinates `y = y₀ + S⁻¹ w` near a point of the sphere. -/
@[expose] noncomputable def seedTrialOpZoom (S : ℝ) (y : Space) (w : Outer) : Outer :=
  (w.1, w.2.1, y + S⁻¹ • w.2.2)

/-- The coordinates of the center. -/
@[expose] def seedTrialOpZoomPoint (z : Outer) : Outer := (z.1, z.2.1, 0)

theorem seedTrialOpZoom_point (S : ℝ) (z : Outer) :
    seedTrialOpZoom S z.2.2 (seedTrialOpZoomPoint z) = z := by
  simp [seedTrialOpZoom, seedTrialOpZoomPoint]

/-- The linear part of the coordinates. -/
private noncomputable def zoomMap (S : ℝ) : Outer →L[ℝ] Outer :=
  (ContinuousLinearMap.fst ℝ ℝ Cell).prod
    ((ContinuousLinearMap.fst ℝ Angles Space ∘L ContinuousLinearMap.snd ℝ ℝ Cell).prod
      (S⁻¹ • (ContinuousLinearMap.snd ℝ Angles Space ∘L ContinuousLinearMap.snd ℝ ℝ Cell)))

private theorem zoomMap_apply (S : ℝ) (w : Outer) : zoomMap S w = (w.1, w.2.1, S⁻¹ • w.2.2) := rfl

private theorem zoom_eq (S : ℝ) (y : Space) :
    seedTrialOpZoom S y = fun w => (0, (0, 0), y) + zoomMap S w :=
  funext fun w => Prod.ext (zero_add _).symm (Prod.ext (zero_add w.2.1).symm rfl)

private theorem hasFDerivAt_zoom (S : ℝ) (y : Space) (w : Outer) :
    HasFDerivAt (seedTrialOpZoom S y) (zoomMap S) w := by
  rw [zoom_eq]
  exact (zoomMap S).hasFDerivAt.const_add _

theorem contDiff_seedTrialOpZoom (S : ℝ) (y : Space) : ContDiff ℝ ∞ (seedTrialOpZoom S y) := by
  rw [zoom_eq]
  exact contDiff_const.add (zoomMap S).contDiff

private theorem norm_zoomMap_le {S : ℝ} (hS : 1 ≤ S) : ‖zoomMap S‖ ≤ 1 := by
  have hS₀ : 0 < S := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul, zoomMap_apply, Prod.norm_def, Prod.norm_def, norm_smul, norm_inv,
    Real.norm_of_nonneg hS₀.le]
  have h₁ : ‖w.2.2‖ ≤ ‖w‖ := (norm_snd_le w.2).trans (norm_snd_le w)
  exact max_le (norm_fst_le w) (max_le ((norm_fst_le w.2).trans (norm_snd_le w))
    ((mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hS)).trans h₁))

/-- The coordinates do not increase the derivatives. -/
private theorem norm_iteratedFDeriv_zoom_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : ℝ} (hS : 1 ≤ S) {f : Outer → F} (i : ℕ) (z : Outer) :
    ContDiffOn ℝ ∞ f seedTrialOpPunctured → z ∈ seedTrialOpPunctured →
    ‖iteratedFDeriv ℝ i (fun w => f (seedTrialOpZoom S z.2.2 w)) (seedTrialOpZoomPoint z)‖ ≤
      ‖iteratedFDeriv ℝ i f z‖ := fun hf hz => by
  let c : Outer := (0, (0, 0), z.2.2)
  let g : Outer → F := fun w => f (c + w)
  let s : Set Outer := {w | c + w ∈ seedTrialOpPunctured}
  have hs : IsOpen s := isOpen_seedTrialOpPunctured.preimage (by fun_prop)
  have hg : ContDiffOn ℝ ∞ g s :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn fun w hw => hw
  have hv : IsOpen (zoomMap S ⁻¹' s) := hs.preimage (zoomMap S).continuous
  have h₀ : c + zoomMap S (seedTrialOpZoomPoint z) = z := by
    have h := congrFun (zoom_eq S z.2.2) (seedTrialOpZoomPoint z)
    exact h.symm.trans (seedTrialOpZoom_point S z)
  have hx : zoomMap S (seedTrialOpZoomPoint z) ∈ s := by
    change c + zoomMap S (seedTrialOpZoomPoint z) ∈ seedTrialOpPunctured
    rwa [h₀]
  have h := (zoomMap S).iteratedFDerivWithin_comp_right hg hs.uniqueDiffOn hv.uniqueDiffOn hx
    (i := i) (cast_le_infty i)
  rw [iteratedFDerivWithin_of_isOpen _ hs hx, iteratedFDerivWithin_of_isOpen _ hv
    (show seedTrialOpZoomPoint z ∈ zoomMap S ⁻¹' s from hx)] at h
  have he : (fun w => f (seedTrialOpZoom S z.2.2 w)) = g ∘ zoomMap S := by
    rw [zoom_eq]
    rfl
  rw [he, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [prod_const]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (norm_zoomMap_le hS))).trans_eq ?_
  rw [iteratedFDeriv_comp_add_left, h₀]

/-- The domain of the coordinates. -/
private noncomputable def zoomDomain (S : ℝ) (y : Space) : Set Outer :=
  seedTrialOpZoom S y ⁻¹' seedTrialOpPunctured

private theorem isOpen_zoomDomain (S : ℝ) (y : Space) : IsOpen (zoomDomain S y) :=
  isOpen_seedTrialOpPunctured.preimage (contDiff_seedTrialOpZoom S y).continuous

private theorem contDiffOn_proj (S : ℝ) (y : Space) (u : Smooth) :
    ContDiffOn ℝ ∞ (fun w => (u : Outer → ℝ) (seedTrialOpProj (seedTrialOpZoom S y w)))
      (zoomDomain S y) := fun w hw =>
  ((joinedSmoothAlgebra_contDiff u).contDiffAt.comp w ((contDiffAt_seedTrialOpProj hw).comp w
    (contDiff_seedTrialOpZoom S y).contDiffAt)).contDiffWithinAt

private theorem contDiffOn_coframe (S : ℝ) (y : Space) (j : Option Letters) :
    ContDiffOn ℝ ∞ (fun w => seedTrialOpCoframe j (seedTrialOpZoom S y w)) (zoomDomain S y) :=
  (contDiffOn_seedTrialOpCoframe j).comp (contDiff_seedTrialOpZoom S y).contDiffOn fun _ hw => hw

/-- The derivative in the coordinates through the letters. -/
private theorem fderiv_zoom {S : ℝ} (hS : S ≠ 0) (y : Space) (u : Smooth) {w : Outer}
    (hw : w ∈ zoomDomain S y) :
    fderiv ℝ (fun w => (u : Outer → ℝ) (seedTrialOpProj (seedTrialOpZoom S y w))) w =
      ∑ j, ((joinedLinearOrderLetter S j u : Outer → ℝ) (seedTrialOpProj (seedTrialOpZoom S y w))) •
        seedTrialOpCoframe j (seedTrialOpZoom S y w) := by
  have h₁ : DifferentiableAt ℝ (fun z => (u : Outer → ℝ) (seedTrialOpProj z))
      (seedTrialOpZoom S y w) := ((joinedSmoothAlgebra_contDiff u).contDiffAt.comp _
        (contDiffAt_seedTrialOpProj hw)).differentiableAt (by simp)
  have h₂ := (h₁.hasFDerivAt.comp w (hasFDerivAt_zoom S y w)).fderiv
  refine h₂.trans ?_
  rw [fderiv_comp_seedTrialOpProj hS u hw]
  refine ContinuousLinearMap.ext fun h => ?_
  rw [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.sum_apply]
  refine sum_congr rfl fun j _ => congrArg (fun t : ℝ => _ * t) ?_
  rcases j with _ | j | j
  · exact one_mul _
  · exact one_mul _
  · change S * (‖(seedTrialOpZoom S y w).2.2‖⁻¹ ^ 2 * inner ℝ _ (S⁻¹ • h.2.2)) =
      ‖(seedTrialOpZoom S y w).2.2‖⁻¹ ^ 2 * inner ℝ _ h.2.2
    rw [inner_smul_right, mul_left_comm, ← mul_assoc S, mul_inv_cancel₀ hS, one_mul]

/-- Section 6.1: the derivatives of `u(x, Θ, y / |y|)` near a point of the unit sphere in the
coordinates `y = y₀ + S⁻¹ w` are bounded by the derivatives of `u` along `∂_x`, the torus and the
scaled rotations. The constant does not depend on `S ≥ 1`. -/
theorem exists_seedTrialOpProj_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℝ, 1 ≤ S → ∀ (u : Smooth)
    (z : Outer), ‖z.2.2‖ = 1 → ∀ i ≤ m, ‖iteratedFDeriv ℝ i
      (fun w => (u : Outer → ℝ) (seedTrialOpProj (seedTrialOpZoom S z.2.2 w)))
        (seedTrialOpZoomPoint z)‖ ≤
        C * smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m u := by
  induction m with
  | zero =>
    refine ⟨1, zero_le_one, fun S _ u z hz i hi => ?_⟩
    obtain rfl := Nat.le_zero.1 hi
    rw [norm_iteratedFDeriv_zero, seedTrialOpZoom_point, seedTrialOpProj_eq hz, one_mul]
    exact le_rfl
  | succ m ih =>
    obtain ⟨C, hC₀, hC⟩ := ih
    obtain ⟨M, hM₀, hM⟩ := exists_coframe_le m
    refine ⟨C + 2 ^ m * C * M, by positivity, fun S hS u z hz i hi => ?_⟩
    have hS₀ : 0 < S := by linarith
    have hJ (n : ℕ) (u : Smooth) :
        0 ≤ smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n u := smallJet_nonneg _ _ _ _
    have hmono : smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m u ≤
        smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) (m + 1) u := smallJet_le_succ _ _ _ _
    obtain hi' | hi' := Nat.lt_or_ge i (m + 1)
    · refine (hC S hS u z hz i (Nat.lt_succ_iff.1 hi')).trans ?_
      exact mul_le_mul (le_add_of_nonneg_right (by positivity)) hmono (hJ _ _) (by positivity)
    obtain rfl : i = m + 1 := le_antisymm hi hi'
    have hU := isOpen_zoomDomain S z.2.2
    have hzU : seedTrialOpZoomPoint z ∈ zoomDomain S z.2.2 := by
      change seedTrialOpZoom S z.2.2 _ ∈ seedTrialOpPunctured
      rw [seedTrialOpZoom_point]
      exact mem_seedTrialOpPunctured hz
    rw [← norm_iteratedFDeriv_fderiv]
    let f (j : Option Letters) (w : Outer) : Outer →L[ℝ] ℝ :=
      ((joinedLinearOrderLetter S j u : Outer → ℝ) (seedTrialOpProj (seedTrialOpZoom S z.2.2 w))) •
        seedTrialOpCoframe j (seedTrialOpZoom S z.2.2 w)
    have he : fderiv ℝ (fun w => (u : Outer → ℝ) (seedTrialOpProj (seedTrialOpZoom S z.2.2 w)))
        =ᶠ[𝓝 (seedTrialOpZoomPoint z)] ∑ j, f j := by
      filter_upwards [hU.mem_nhds hzU] with w hw
      rw [Finset.sum_apply]
      exact fderiv_zoom hS₀.ne' _ u hw
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
    have hterm (j : Option Letters) : ContDiffOn ℝ ∞ (f j) (zoomDomain S z.2.2) :=
      (contDiffOn_proj S _ _).smul (contDiffOn_coframe S _ j)
    rw [iteratedFDeriv_sum_apply fun j _ =>
      ((hterm j).contDiffAt (hU.mem_nhds hzU)).of_le (cast_le_infty m)]
    refine (norm_sum_le _ _).trans ?_
    have hone (j : Option Letters) : ‖iteratedFDeriv ℝ m (f j) (seedTrialOpZoomPoint z)‖ ≤
        2 ^ m * C * M * smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
            (joinedLinearOrderLetter S j u) := by
      have h := norm_iteratedFDerivWithin_smul_le
        (contDiffOn_proj S z.2.2 (joinedLinearOrderLetter S j u)) (contDiffOn_coframe S z.2.2 j)
          hU.uniqueDiffOn hzU (n := m) (cast_le_infty m)
      simp only [iteratedFDerivWithin_of_isOpen _ hU hzU] at h
      refine h.trans ?_
      set J := smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
        (joinedLinearOrderLetter S j u) with hJdef
      calc _ ≤ ∑ i ∈ range (m + 1), (m.choose i : ℝ) * ((C * J) * M) := by
            refine sum_le_sum fun i hi => ?_
            have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left (mul_le_mul (hC S hS _ z hz i hi') ?_
              (norm_nonneg _) (by have := hJ m (joinedLinearOrderLetter S j u); positivity))
              (Nat.cast_nonneg _)
            exact (norm_iteratedFDeriv_zoom_le hS (m - i) z (contDiffOn_seedTrialOpCoframe j)
              (mem_seedTrialOpPunctured hz)).trans (hM j _ (Nat.sub_le _ _) z hz)
        _ = 2 ^ m * ((C * J) * M) := by
            rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
        _ = _ := by ring
    refine (sum_le_sum fun j _ => hone j).trans ?_
    rw [← mul_sum]
    have hlast := sum_smallJet_le (joinedLinearPoint z) (joinedLinearOrderLetter S) m u
    exact (mul_le_mul_of_nonneg_left hlast (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) (hJ _ _))

/-- The vector field of a letter in the coordinates. -/
private noncomputable def field (S : ℝ) (y : Space) : Option Letters → Outer → Outer
  | none, _ => (1, (0, 0), 0)
  | some (Sum.inl i), _ => (0, (if i = 0 then (1, 0) else (0, 1)), 0)
  | some (Sum.inr i), w => (0, (0, 0), joinedRotation i y) + S⁻¹ • ((ContinuousLinearMap.inr ℝ ℝ Cell ∘L
      ContinuousLinearMap.inr ℝ Angles Space) ∘L joinedRotation i ∘L
        (ContinuousLinearMap.snd ℝ Angles Space ∘L ContinuousLinearMap.snd ℝ ℝ Cell)) w

private theorem letter_eq (S : ℝ) (y : Space) (j : Option Letters) (u : Smooth) (w : Outer) :
    (joinedLinearOrderLetter S j u : Outer → ℝ) (seedTrialOpZoom S y w) =
      fderiv ℝ (fun w => (u : Outer → ℝ) (seedTrialOpZoom S y w)) w (field S y j w) := by
  have h₁ := (((joinedSmoothAlgebra_contDiff u).differentiable (by simp)
    (seedTrialOpZoom S y w)).hasFDerivAt.comp w (hasFDerivAt_zoom S y w)).fderiv
  have h₂ : fderiv ℝ (fun w => (u : Outer → ℝ) (seedTrialOpZoom S y w)) w (field S y j w) =
      fderiv ℝ (u : Outer → ℝ) (seedTrialOpZoom S y w) (zoomMap S (field S y j w)) :=
    congrArg (fun L : Outer →L[ℝ] ℝ => L (field S y j w)) h₁
  rw [h₂]
  rcases j with _ | j | j
  · change fderiv ℝ (u : Outer → ℝ) _ ((1, 0) + 0) = _
    congr 1
    simp only [zoomMap_apply, field, smul_zero, add_zero]
    rfl
  · change fderiv ℝ (u : Outer → ℝ) _ ((0, (if j = 0 then (1, 0) else (0, 1)), 0) + 0) = _
    congr 1
    simp [zoomMap_apply, field]
  · change fderiv ℝ (u : Outer → ℝ) _ (0 + joinedOuterRotation S j _) = _
    congr 1
    rw [zero_add, joinedOuterRotation_apply, zoomMap_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : ℝ) = 0 + S⁻¹ * 0
      rw [mul_zero, add_zero]
    · change (0 : Angles) = 0 + S⁻¹ • 0
      rw [smul_zero, add_zero]
    · change S⁻¹ • joinedRotation j (y + S⁻¹ • w.2.2) =
        S⁻¹ • (joinedRotation j y + S⁻¹ • joinedRotation j w.2.2)
      rw [map_add, map_smul]

private theorem norm_rotation_le (i : Fin 3) (y : Space) : ‖joinedRotation i y‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> simp [joinedRotation, Fin.sum_univ_three] <;> nlinarith [sq_nonneg (y 0),
    sq_nonneg (y 1), sq_nonneg (y 2)]

private theorem field_bound {S : ℝ} (hS : 1 ≤ S) {y : Space} (hy : ‖y‖ = 1) (j : Option Letters) :
    ContDiff ℝ ∞ (field S y j) ∧ ∀ w : Outer, w.2.2 = 0 → ∀ i,
      ‖iteratedFDeriv ℝ i (field S y j) w‖ ≤ 1 := by
  have hc (c : Outer) (h : ‖c‖ ≤ 1) (i : ℕ) (z : Outer) :
      ‖iteratedFDeriv ℝ i (fun _ : Outer => c) z‖ ≤ 1 := by
    cases i with
    | zero => rwa [norm_iteratedFDeriv_zero]
    | succ i =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
      exact zero_le_one
  rcases j with _ | j | j
  · exact ⟨contDiff_const, fun z _ i => hc _ (by simp [Prod.norm_def]) i z⟩
  · refine ⟨contDiff_const, fun z _ i => hc _ ?_ i z⟩
    fin_cases j <;> simp [Prod.norm_def]
  · set T : Outer →L[ℝ] Outer := S⁻¹ • ((ContinuousLinearMap.inr ℝ ℝ Cell ∘L
      ContinuousLinearMap.inr ℝ Angles Space) ∘L joinedRotation j ∘L
        (ContinuousLinearMap.snd ℝ Angles Space ∘L ContinuousLinearMap.snd ℝ ℝ Cell)) with hT
    have he : field S y (some (Sum.inr j)) = fun w => (0, (0, 0), joinedRotation j y) + T w := rfl
    have hS₀ : 0 < S := by linarith
    have hTa (w : Outer) : T w = (0, (0, 0), S⁻¹ • joinedRotation j w.2.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · exact mul_zero _
      · exact smul_zero _
    have hL : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul, hTa, Prod.norm_def, Prod.norm_def, norm_smul, norm_inv,
        Real.norm_of_nonneg hS₀.le]
      have h₁ : ‖w.2.2‖ ≤ ‖w‖ := (norm_snd_le w.2).trans (norm_snd_le w)
      refine max_le (by simp) (max_le (by simp) ?_)
      exact ((mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hS)).trans
        (norm_rotation_le j _)).trans h₁
    rw [he]
    refine ⟨contDiff_const.add T.contDiff, fun w hw i => ?_⟩
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero, hTa, hw, map_zero, smul_zero]
      refine (le_of_eq ?_).trans ((norm_rotation_le j y).trans hy.le)
      simp [Prod.norm_def]
    | succ i =>
      have hd : fderiv ℝ (fun w => (0, (0, 0), joinedRotation j y) + T w) = fun _ => T :=
        funext fun w => (T.hasFDerivAt.const_add _).fderiv
      rw [← norm_iteratedFDeriv_fderiv, hd]
      cases i with
      | zero => rwa [norm_iteratedFDeriv_zero]
      | succ i =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
        exact zero_le_one

/-- The derivatives along the letters are bounded by the derivatives in the coordinates. -/
theorem smallJet_letter_le_of_jet {S : ℝ} (hS : 1 ≤ S) (m : ℕ) {u : Smooth} {z : Outer}
    (hz : ‖z.2.2‖ = 1) {A : ℝ} (h : ∀ i ≤ m, ‖iteratedFDeriv ℝ i
      (fun w => (u : Outer → ℝ) (seedTrialOpZoom S z.2.2 w)) (seedTrialOpZoomPoint z)‖ ≤ A) :
    smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m u ≤ (8 * 2 ^ m) ^ m * A := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (h 0 (Nat.zero_le m))
  induction m generalizing u A with
  | zero =>
    have h₀ := h 0 le_rfl
    rw [norm_iteratedFDeriv_zero, seedTrialOpZoom_point] at h₀
    simpa [smallJet, joinedLinearPoint_apply] using h₀
  | succ m ih =>
    have hj (j : Option Letters) : smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
        (joinedLinearOrderLetter S j u) ≤ (8 * 2 ^ m) ^ m * (2 ^ m * A) := by
      refine ih (fun i hi => ?_) (by positivity)
      have he : (fun w => (joinedLinearOrderLetter S j u : Outer → ℝ) (seedTrialOpZoom S z.2.2 w)) =
          fun w => fderiv ℝ (fun w => (u : Outer → ℝ) (seedTrialOpZoom S z.2.2 w)) w
            (field S z.2.2 j w) := funext (letter_eq S _ j u)
      have hd : ContDiff ℝ ∞ (fderiv ℝ fun w => (u : Outer → ℝ) (seedTrialOpZoom S z.2.2 w)) :=
        ((joinedSmoothAlgebra_contDiff u).comp (contDiff_seedTrialOpZoom S _)).fderiv_right
          (m := ∞) (by simp)
      rw [he]
      refine (norm_iteratedFDeriv_clm_apply hd (field_bound hS hz j).1 _ (cast_le_infty i)).trans ?_
      calc _ ≤ ∑ a ∈ range (i + 1), (i.choose a : ℝ) * A := by
            refine sum_le_sum fun a ha => ?_
            have ha' := Nat.lt_succ_iff.1 (mem_range.1 ha)
            rw [mul_assoc, norm_iteratedFDeriv_fderiv]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact (mul_le_mul (h (a + 1) (by omega)) ((field_bound hS hz j).2 _ rfl _)
              (norm_nonneg _) hA).trans_eq (mul_one A)
        _ = 2 ^ i * A := by
            rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ 2 ^ m * A := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) hA
    have h₀ : joinedLinearPoint z u ≤ A := by
      have h₀ := h 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero, seedTrialOpZoom_point] at h₀
      exact h₀
    change joinedLinearPoint z u + ∑ j, smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
      (joinedLinearOrderLetter S j u) ≤ _
    have hcard : (Fintype.card (Option Letters) : ℝ) = 6 := by
      norm_num [Fintype.card_option, Fintype.card_sum]
    have hsum : ∑ j, smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
        (joinedLinearOrderLetter S j u) ≤ 6 * ((8 * 2 ^ m) ^ m * (2 ^ m * A)) := by
      refine (sum_le_sum fun j _ => hj j).trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul, hcard]
    have hp : (1 : ℝ) ≤ (8 * 2 ^ m) ^ m := one_le_pow₀ (by
      have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
      linarith)
    have hp' : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    have hpp : (8 * 2 ^ m : ℝ) ^ m ≤ (8 * 2 ^ (m + 1)) ^ m := by
      refine pow_le_pow_left₀ (by positivity) ?_ m
      rw [pow_succ]
      linarith
    calc _ ≤ A + 6 * ((8 * 2 ^ m) ^ m * (2 ^ m * A)) := add_le_add h₀ hsum
      _ ≤ (8 * 2 ^ m) ^ m * (2 ^ m * A) + 6 * ((8 * 2 ^ m) ^ m * (2 ^ m * A)) := by
          refine add_le_add_left ?_ _
          calc A = 1 * (1 * A) := by ring
            _ ≤ _ := mul_le_mul hp (mul_le_mul_of_nonneg_right hp' hA) (by positivity)
              (by positivity)
      _ = (8 * 2 ^ m) ^ m * (7 * 2 ^ m * A) := by ring
      _ ≤ (8 * 2 ^ (m + 1)) ^ m * (8 * 2 ^ (m + 1) * A) := by
          refine mul_le_mul hpp (mul_le_mul_of_nonneg_right ?_ hA) (by positivity) (by positivity)
          rw [pow_succ]
          linarith
      _ = _ := by ring

end NLW
